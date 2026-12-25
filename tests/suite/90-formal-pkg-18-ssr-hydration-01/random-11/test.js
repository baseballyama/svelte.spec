import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.csp-invalid', 'api.render.html-alias', 'api.render.html-deprecated', 'api.render.props', 'api.render.props-default', 'api.render.result', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component without asynchronous work gives what the model says (seed 11, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { p: null, q: null, x: undefined }, idPrefix: '', csp: {} }, [
			['await', {"head":"<meta><meta>","body":"<b>-</b><b>/</b><span></span><b>false-</b><b>false-</b><b>false-</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta><meta>","body":"<b>-</b><b>/</b><span></span><b>false-</b><b>false-</b><b>false-</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { p: undefined, q: 's', x: undefined }, csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}],
		[{ props: { p: '' }, csp: {} }, [
			['await', {"head":"<meta><meta name=\"fallback\">","body":"<b>-</b><b>fallback/</b><span title=\"\"></span><b>true-</b><b>true-</b><b>true-</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta><meta name=\"fallback\">","body":"<b>-</b><b>fallback/</b><span title=\"\"></span><b>true-</b><b>true-</b><b>true-</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { p: undefined, q: undefined }, csp: { nonce: '', hash: true } }, [
			['html', "<b>-</b><b>fallback/</b><span title=\"3\"></span><b>false-</b><b>false-</b><b>false-</b><i>1</i>"],
			['body', "<b>-</b><b>fallback/</b><span title=\"3\"></span><b>false-</b><b>false-</b><b>false-</b><i>1</i>"],
			['head', "<meta><meta name=\"fallback\">"]
		]],
		[{ idPrefix: 'a' }, [
			['await', {"head":"<meta><meta name=\"fallback\">","body":"<b>-</b><b>fallback/</b><span title=\"3\"></span><b>false-</b><b>false-</b><b>false-</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta><meta name=\"fallback\">","body":"<b>-</b><b>fallback/</b><span title=\"3\"></span><b>false-</b><b>false-</b><b>false-</b><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { p: 0, q: true, x: 3 }, idPrefix: 'a--b', csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}]
	])
});
