import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydratable.csp.none', 'api.render.html-deprecated', 'api.render.props', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component that calls hydratable gives what the model says (seed 1, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { p: true, x: '<&' }, idPrefix: '' }, [
			['body', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}]
		]],
		[{ props: { q: 3, x: 3 } }, [
			['html', {"error":"server_context_required"}],
			['body', {"error":"server_context_required"}],
			['head', {"error":"server_context_required"}]
		]],
		[{ props: { p: '<&', q: '<&', x: undefined } }, [
			['body', {"error":"server_context_required"}],
			['head', {"error":"server_context_required"}],
			['head', {"error":"server_context_required"}]
		]],
		[{ props: { p: 3, q: 's', x: true }, idPrefix: 'a-b' }, [
			['await', {"head":"<meta name=\"3\">","body":"<p>s-true</p><p>s-3</p><p>-true</p><div><b>2-3</b></div><b>true-true</b><em>1</em><em>1</em><b>true-true</b><em>1</em><em>1</em><b>true-true</b><em>1</em><em>1</em><div><p>-</p></div><i>1</i>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}],
			['await', {"head":"<meta name=\"3\">","body":"<p>s-true</p><p>s-3</p><p>-true</p><div><b>2-3</b></div><b>true-true</b><em>1</em><em>1</em><b>true-true</b><em>1</em><em>1</em><b>true-true</b><em>1</em><em>1</em><div><p>-</p></div><i>1</i>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]],
		[{ props: { p: 0, q: true, x: undefined } }, [
			['await', {"head":"<meta name=\"0\">","body":"<p>true-</p><p>true-0</p><div><p>-</p></div><i>1</i>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}],
			['await', {"head":"<meta name=\"0\">","body":"<p>true-</p><p>true-0</p><div><p>-</p></div><i>1</i>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]],
		[{ props: { p: 3, q: 3 } }, [
			['head', {"error":"server_context_required"}],
			['head', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}]
		]]
	])
});
