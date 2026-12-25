import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydratable.csp.hash', 'api.hydratable.csp.nonce', 'api.hydratable.csp.nonce-empty', 'api.hydratable.csp.none', 'api.render.csp-invalid', 'api.render.html-deprecated', 'api.render.props', 'api.render.props-default', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component that calls hydratable gives what the model says (seed 32, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { p: '', q: '', x: true }, idPrefix: '', csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}],
		[undefined, [
			['await', {"head":"<meta name=\"true\">","body":"<p>2-true</p><div><b>2-3</b><span title=\"true\">2</span><p>true-</p><div><b>-2</b></div></div><span title=\"3\">3</span><em>1</em>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}],
			['html', {"error":"server_context_required"}],
			['body', {"error":"server_context_required"}],
			['body', {"error":"server_context_required"}]
		]],
		[{ props: { q: '' }, csp: { nonce: '', hash: true } }, [
			['await', {"head":"<meta name=\"true\">","body":"<p>2-true</p><div><b>2-3</b><span title=\"true\">2</span><p>true-</p><div><b>-2</b></div></div><span title=\"3\">3</span><em>1</em>","html":{"error":"html_deprecated"},"script":{},"hashes":["hash of the script"]}],
			['body', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['body', {"error":"server_context_required"}]
		]],
		[{ props: { p: '' }, csp: { nonce: 'n0' } }, [
			['head', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['head', {"error":"server_context_required"}],
			['await', {"head":"<meta name=\"\">","body":"<p>2-</p><div><b>2-3</b><span title=\"\">2</span><p>-</p><div><b>-2</b></div></div><span title=\"3\">3</span><em>1</em>","html":{"error":"html_deprecated"},"script":{"nonce":"n0"},"hashes":[]}]
		]],
		[{}, [
			['await', {"head":"<meta name=\"true\">","body":"<p>2-true</p><div><b>2-3</b><span title=\"true\">2</span><p>true-</p><div><b>-2</b></div></div><span title=\"3\">3</span><em>1</em>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}],
			['html', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}]
		]],
		[{ idPrefix: 'a' }, [
			['html', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['await', {"head":"<meta name=\"true\">","body":"<p>2-true</p><div><b>2-3</b><span title=\"true\">2</span><p>true-</p><div><b>-2</b></div></div><span title=\"3\">3</span><em>1</em>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]]
	])
});
