import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.html-deprecated', 'api.render.props', 'api.render.thenable', 'async.ssr.sync-invalid'],
	description: "Reading and awaiting render results of a random component with await expressions gives what the model says (seed 19, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { q: true, x: 's' }, csp: { nonce: '', hash: true } }, [
			['await', {"head":"<meta>","body":"<b>-n</b><span>true</span><span title=\"true\">true</span><p>false-</p><b>-1</b><b>-2</b><b>-3</b><span title=\"true\">true</span>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['html', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}],
			['head', {"error":"await_invalid"}]
		]],
		[{ props: { p: 3, q: 0, x: null }, csp: {} }, [
			['head', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}],
			['body', {"error":"await_invalid"}],
			['await', {"head":"<meta>","body":"<b>-3</b><span title=\"3\">0</span><span title=\"0\">0</span><p>false-</p><b>3-1</b><b>3-2</b><b>3-3</b><span title=\"0\">0</span>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { p: 's', q: null, x: 3 } }, [
			['body', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}],
			['await', {"head":"<meta>","body":"<b>-s</b><span title=\"s\"></span><span></span><p>false-</p><b>s-1</b><b>s-2</b><b>s-3</b><span></span>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { p: undefined }, csp: { hash: true } }, [
			['await', {"head":"<meta>","body":"<b>-n</b><span></span><span></span><p>false-</p><b>-1</b><b>-2</b><b>-3</b><span></span>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['html', {"error":"await_invalid"}],
			['head', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}]
		]],
		[{ props: { x: '' }, idPrefix: 'a' }, [
			['await', {"head":"<meta>","body":"<b>-n</b><span></span><span></span><p>false-</p><b>-1</b><b>-2</b><b>-3</b><span></span>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['body', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}],
			['head', {"error":"await_invalid"}]
		]],
		[{ props: { p: true, q: '', x: null } }, [
			['await', {"head":"<meta>","body":"<b>-true</b><span title=\"true\"></span><span title=\"\"></span><p>false-</p><b>true-1</b><b>true-2</b><b>true-3</b><span title=\"\"></span>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['head', {"error":"await_invalid"}],
			['body', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}]
		]]
	])
});
