import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.html-deprecated', 'api.render.props', 'api.render.thenable', 'async.ssr.sync-invalid'],
	description: "Reading and awaiting render results of a random component with await expressions gives what the model says (seed 24, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { p: '<&', x: 's' }, csp: {} }, [
			['await', {"head":"<meta name=\"s\"><meta name=\"s\">","body":"<p>s-</p><b>s/</b><b>s/</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta name=\"s\"><meta name=\"s\">","body":"<p>s-</p><b>s/</b><b>s/</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { p: '<&' }, idPrefix: 'a', csp: { nonce: '', hash: true } }, [
			['body', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}]
		]],
		[{ props: { q: 's', x: true }, idPrefix: 'a-b', csp: { nonce: 'n0' } }, [
			['await', {"head":"<meta name=\"true\"><meta name=\"true\">","body":"<p>true-</p><b>true/</b><b>true/</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta name=\"true\"><meta name=\"true\">","body":"<p>true-</p><b>true/</b><b>true/</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: {} }, [
			['await', {"head":"<meta name=\"fallback\"><meta name=\"fallback\">","body":"<p>n-</p><b>fallback/</b><b>fallback/</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta name=\"fallback\"><meta name=\"fallback\">","body":"<p>n-</p><b>fallback/</b><b>fallback/</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { p: 0, x: '' } }, [
			['await', {"head":"<meta name=\"\"><meta name=\"\">","body":"<p>-</p><b>/</b><b>/</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta name=\"\"><meta name=\"\">","body":"<p>-</p><b>/</b><b>/</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { p: 3, x: null } }, [
			['body', {"error":"await_invalid"}],
			['head', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}]
		]]
	])
});
