import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.html-deprecated', 'api.render.props', 'api.render.thenable', 'async.ssr.sync-invalid'],
	description: "Reading and awaiting render results of a random component with await expressions gives what the model says (seed 31, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { p: '', x: null } }, [
			['body', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}]
		]],
		[{ props: { x: 's' } }, [
			['await', {"head":"<meta>","body":"<b>-true</b><em>1</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta>","body":"<b>-true</b><em>1</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { p: true, q: 0, x: 3 } }, [
			['html', {"error":"await_invalid"}],
			['head', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}]
		]],
		[{ props: { x: 3 }, csp: {} }, [
			['await', {"head":"<meta>","body":"<b>-true</b><em>1</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta>","body":"<b>-true</b><em>1</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[undefined, [
			['body', {"error":"await_invalid"}],
			['head', {"error":"await_invalid"}],
			['body', {"error":"await_invalid"}]
		]],
		[{ props: { p: '<&', q: '', x: null } }, [
			['await', {"head":"<meta name=\"&lt;&amp;\">","body":"<b>&lt;&amp;-false</b><em>1</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta name=\"&lt;&amp;\">","body":"<b>&lt;&amp;-false</b><em>1</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]]
	])
});
