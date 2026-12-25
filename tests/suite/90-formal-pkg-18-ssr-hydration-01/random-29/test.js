import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.csp-invalid', 'api.render.html-alias', 'api.render.id-prefix-invalid', 'api.render.props', 'api.render.props-default', 'api.render.result', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component without asynchronous work gives what the model says (seed 29, without async mode)",
	kind: 'runtime',
	modes: ['server'],
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { p: true, q: '<&' } }, [
			['head', "<meta name=\"true\"><meta name=\"1\"><meta name=\"2\"><meta name=\"3\">"],
			['html', "<p>false-false</p><div><p>false-true</p><p>false-true</p><b>1/</b><span title=\"true\">true</span><p>false-true</p><b>2/</b><span title=\"true\">true</span><p>false-true</p><b>3/</b><span title=\"true\">true</span></div><i>1</i>"],
			['html', "<p>false-false</p><div><p>false-true</p><p>false-true</p><b>1/</b><span title=\"true\">true</span><p>false-true</p><b>2/</b><span title=\"true\">true</span><p>false-true</p><b>3/</b><span title=\"true\">true</span></div><i>1</i>"]
		]],
		[{ props: { p: 0, q: 0 }, idPrefix: 'a-b', csp: { nonce: '', hash: true } }, [
			['html', "<p>false-false</p><div><p>false-0</p><p>false-0</p><b>1/</b><span title=\"0\">0</span><p>false-0</p><b>2/</b><span title=\"0\">0</span><p>false-0</p><b>3/</b><span title=\"0\">0</span></div><i>1</i>"],
			['body', "<p>false-false</p><div><p>false-0</p><p>false-0</p><b>1/</b><span title=\"0\">0</span><p>false-0</p><b>2/</b><span title=\"0\">0</span><p>false-0</p><b>3/</b><span title=\"0\">0</span></div><i>1</i>"],
			['html', "<p>false-false</p><div><p>false-0</p><p>false-0</p><b>1/</b><span title=\"0\">0</span><p>false-0</p><b>2/</b><span title=\"0\">0</span><p>false-0</p><b>3/</b><span title=\"0\">0</span></div><i>1</i>"]
		]],
		[{ idPrefix: 'a--b', csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}],
		[{ props: { q: true }, idPrefix: 'a--b', csp: { nonce: '', hash: true } }, [
			['await', {"error":"invalid_id_prefix"}],
			['await', {"error":"invalid_id_prefix"}]
		]],
		[{}, [
			['html', "<p>false-false</p><div><p>false-</p><p>false-</p><b>1/</b><span></span><p>false-</p><b>2/</b><span></span><p>false-</p><b>3/</b><span></span></div><i>1</i>"],
			['body', "<p>false-false</p><div><p>false-</p><p>false-</p><b>1/</b><span></span><p>false-</p><b>2/</b><span></span><p>false-</p><b>3/</b><span></span></div><i>1</i>"],
			['html', "<p>false-false</p><div><p>false-</p><p>false-</p><b>1/</b><span></span><p>false-</p><b>2/</b><span></span><p>false-</p><b>3/</b><span></span></div><i>1</i>"]
		]],
		[{ props: {} }, [
			['await', {"head":"<meta><meta name=\"1\"><meta name=\"2\"><meta name=\"3\">","body":"<p>false-false</p><div><p>false-</p><p>false-</p><b>1/</b><span></span><p>false-</p><b>2/</b><span></span><p>false-</p><b>3/</b><span></span></div><i>1</i>","html":"<p>false-false</p><div><p>false-</p><p>false-</p><b>1/</b><span></span><p>false-</p><b>2/</b><span></span><p>false-</p><b>3/</b><span></span></div><i>1</i>","script":null,"hashes":[]}],
			['await', {"head":"<meta><meta name=\"1\"><meta name=\"2\"><meta name=\"3\">","body":"<p>false-false</p><div><p>false-</p><p>false-</p><b>1/</b><span></span><p>false-</p><b>2/</b><span></span><p>false-</p><b>3/</b><span></span></div><i>1</i>","html":"<p>false-false</p><div><p>false-</p><p>false-</p><b>1/</b><span></span><p>false-</p><b>2/</b><span></span><p>false-</p><b>3/</b><span></span></div><i>1</i>","script":null,"hashes":[]}]
		]]
	])
});
