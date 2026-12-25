import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.csp-invalid', 'api.render.html-deprecated', 'api.render.props', 'api.render.props-default', 'api.render.result', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component without asynchronous work gives what the model says (seed 16, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[undefined, [
			['body', "<b>-</b><em>2</em><div><p>-</p></div><i>1</i>"],
			['head', "<meta>"],
			['head', "<meta>"]
		]],
		[{ props: { q: null, x: 3 } }, [
			['await', {"head":"<meta>","body":"<b>3-</b><em>2</em><div><p>-</p></div><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta>","body":"<b>3-</b><em>2</em><div><p>-</p></div><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { q: true, x: 's' }, csp: { nonce: '', hash: true } }, [
			['await', {"head":"<meta name=\"true\">","body":"<b>s-</b><em>2</em><div><p>true-</p></div><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta name=\"true\">","body":"<b>s-</b><em>2</em><div><p>true-</p></div><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { p: true, x: 0 }, idPrefix: 'a' }, [
			['html', "<b>0-true</b><em>1</em><div><p>-true</p></div><i>1</i>"],
			['head', "<meta>"],
			['html', "<b>0-true</b><em>1</em><div><p>-true</p></div><i>1</i>"]
		]],
		[{ idPrefix: 'a--b', csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}],
		[{ props: { x: '' }, csp: { nonce: '', hash: true } }, [
			['head', "<meta>"],
			['head', "<meta>"],
			['body', "<b>-</b><em>2</em><div><p>-</p></div><i>1</i>"]
		]]
	])
});
