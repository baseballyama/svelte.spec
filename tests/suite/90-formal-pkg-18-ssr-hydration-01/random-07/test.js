import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.html-deprecated', 'api.render.id-prefix-invalid', 'api.render.props', 'api.render.thenable', 'async.ssr.sync-invalid'],
	description: "Reading and awaiting render results of a random component with await expressions gives what the model says (seed 7, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { p: '<&', q: null }, csp: { nonce: 'n0' } }, [
			['head', {"error":"await_invalid"}],
			['head', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}]
		]],
		[{ props: { p: undefined, q: '<&' } }, [
			['body', {"error":"await_invalid"}],
			['body', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}]
		]],
		[{ props: { p: 0, x: 3 }, idPrefix: '', csp: { hash: true } }, [
			['await', {"head":"<meta name=\"3\"><meta name=\"n\">","body":"<b>3-</b><b>n/</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta name=\"3\"><meta name=\"n\">","body":"<b>3-</b><b>n/</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { p: 0, q: '<&', x: 3 }, csp: { hash: true } }, [
			['await', {"head":"<meta name=\"3\"><meta name=\"n\">","body":"<b>3-</b><b>n/</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta name=\"3\"><meta name=\"n\">","body":"<b>3-</b><b>n/</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { p: true, q: '', x: 3 } }, [
			['await', {"head":"<meta name=\"3\"><meta name=\"n\">","body":"<b>3-</b><b>n/</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta name=\"3\"><meta name=\"n\">","body":"<b>3-</b><b>n/</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: {}, idPrefix: 'a--b' }, [
			['await', {"error":"invalid_id_prefix"}],
			['await', {"error":"invalid_id_prefix"}]
		]]
	])
});
