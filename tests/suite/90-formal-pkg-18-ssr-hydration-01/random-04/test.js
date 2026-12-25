import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydratable.csp.hash', 'api.hydratable.csp.nonce', 'api.hydratable.csp.nonce-empty', 'api.hydratable.csp.none', 'api.render.html-deprecated', 'api.render.props', 'api.render.props-default', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component that calls hydratable gives what the model says (seed 4, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ idPrefix: '', csp: { nonce: 'n0' } }, [
			['await', {"head":"<meta><meta name=\"fallback\"><meta name=\"fallback\">","body":"<b>2-2</b><div><p>-</p></div><b>-</b><b>fallback/</b><b>fallback/2</b>","html":{"error":"html_deprecated"},"script":{"nonce":"n0"},"hashes":[]}],
			['html', {"error":"server_context_required"}],
			['head', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}]
		]],
		[{ props: { p: null, q: '<&', x: '<&' }, idPrefix: '', csp: { nonce: '', hash: true } }, [
			['body', {"error":"server_context_required"}],
			['body', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['await', {"head":"<meta><meta><meta>","body":"<b>2-2</b><div><p>&lt;&amp;-&lt;&amp;</p></div><b>-&lt;&amp;</b><b>/</b><b>/2</b>","html":{"error":"html_deprecated"},"script":{},"hashes":["hash of the script"]}]
		]],
		[{ props: { q: undefined } }, [
			['await', {"head":"<meta><meta name=\"fallback\"><meta name=\"fallback\">","body":"<b>2-2</b><div><p>-</p></div><b>-</b><b>fallback/</b><b>fallback/2</b>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}],
			['body', {"error":"server_context_required"}],
			['head', {"error":"server_context_required"}],
			['body', {"error":"server_context_required"}]
		]],
		[{ props: { p: 3 } }, [
			['body', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['head', {"error":"server_context_required"}],
			['await', {"head":"<meta name=\"3\"><meta name=\"3\"><meta name=\"3\">","body":"<b>2-2</b><div><p>-</p></div><b>3-</b><b>3/</b><b>3/2</b>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]],
		[{ props: { p: '<&', x: true } }, [
			['head', {"error":"server_context_required"}],
			['head', {"error":"server_context_required"}],
			['body', {"error":"server_context_required"}],
			['await', {"head":"<meta name=\"&lt;&amp;\"><meta name=\"&lt;&amp;\"><meta name=\"&lt;&amp;\">","body":"<b>2-2</b><div><p>-</p></div><b>&lt;&amp;-</b><b>&lt;&amp;/</b><b>&lt;&amp;/2</b>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]],
		[{ props: { p: true, q: undefined }, csp: { nonce: '', hash: true } }, [
			['html', {"error":"server_context_required"}],
			['body', {"error":"server_context_required"}],
			['body', {"error":"server_context_required"}],
			['await', {"head":"<meta name=\"true\"><meta name=\"true\"><meta name=\"true\">","body":"<b>2-2</b><div><p>-</p></div><b>true-</b><b>true/</b><b>true/2</b>","html":{"error":"html_deprecated"},"script":{},"hashes":["hash of the script"]}]
		]]
	])
});
