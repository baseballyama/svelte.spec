import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydratable.csp.none', 'api.render.html-deprecated', 'api.render.props', 'api.render.props-default', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component that calls hydratable gives what the model says (seed 26, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { p: true, q: null, x: true } }, [
			['body', {"error":"server_context_required"}],
			['body', {"error":"server_context_required"}],
			['head', {"error":"server_context_required"}],
			['await', {"head":"<meta><meta name=\"true\"><meta>","body":"<b>2-true</b><b>true/</b><b>/</b>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]],
		[{ props: { p: 's', q: undefined, x: 0 } }, [
			['head', {"error":"server_context_required"}],
			['body', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['await', {"head":"<meta name=\"3\"><meta name=\"s\"><meta name=\"3\">","body":"<b>2-0</b><b>s/</b><b>3/3</b>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]],
		[{ props: { p: 0, x: 0 } }, [
			['await', {"head":"<meta name=\"3\"><meta name=\"0\"><meta name=\"3\">","body":"<b>2-0</b><b>0/</b><b>3/3</b>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}],
			['head', {"error":"server_context_required"}],
			['head', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}]
		]],
		[{}, [
			['body', {"error":"server_context_required"}],
			['body', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['await', {"head":"<meta name=\"3\"><meta name=\"3\"><meta name=\"3\">","body":"<b>2-</b><b>3/</b><b>3/3</b>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]],
		[{ props: { p: 3, q: undefined } }, [
			['body', {"error":"server_context_required"}],
			['body', {"error":"server_context_required"}],
			['head', {"error":"server_context_required"}],
			['await', {"head":"<meta name=\"3\"><meta name=\"3\"><meta name=\"3\">","body":"<b>2-</b><b>3/</b><b>3/3</b>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]],
		[{ props: { q: 0, x: 0 }, idPrefix: '' }, [
			['html', {"error":"server_context_required"}],
			['head', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['await', {"head":"<meta name=\"0\"><meta name=\"3\"><meta name=\"0\">","body":"<b>2-0</b><b>3/</b><b>0/0</b>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]]
	])
});
