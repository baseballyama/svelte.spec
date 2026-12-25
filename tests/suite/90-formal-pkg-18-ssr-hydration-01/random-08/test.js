import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.csp-invalid', 'api.render.html-deprecated', 'api.render.props-default', 'api.render.thenable', 'async.ssr.sync-invalid'],
	description: "Reading and awaiting render results of a random component with await expressions gives what the model says (seed 8, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { q: 's', x: undefined }, csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}],
		[{ props: { p: '', q: undefined }, idPrefix: '' }, [
			['head', {"error":"await_invalid"}],
			['head', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}]
		]],
		[{}, [
			['await', {"head":"<meta><meta name=\"fallback\">","body":"<p>-</p><b>fallback/n</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta><meta name=\"fallback\">","body":"<p>-</p><b>fallback/n</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { q: true } }, [
			['html', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}],
			['body', {"error":"await_invalid"}]
		]],
		[{ props: { p: true, q: null }, csp: { hash: true } }, [
			['html', {"error":"await_invalid"}],
			['body', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}]
		]],
		[{ props: {}, idPrefix: 'a', csp: {} }, [
			['await', {"head":"<meta><meta name=\"fallback\">","body":"<p>-</p><b>fallback/n</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta><meta name=\"fallback\">","body":"<p>-</p><b>fallback/n</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]]
	])
});
