import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.csp-invalid', 'api.render.html-alias', 'api.render.props', 'api.render.props-default', 'api.render.result', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component without asynchronous work gives what the model says (seed 9, without async mode)",
	kind: 'runtime',
	modes: ['server'],
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { x: 's' }, idPrefix: '', csp: { hash: true } }, [
			['body', "<b>-0</b><div><b>-0</b><span></span><span></span></div><b>false/</b><i>1</i>"],
			['head', "<meta><meta name=\"false\">"],
			['html', "<b>-0</b><div><b>-0</b><span></span><span></span></div><b>false/</b><i>1</i>"]
		]],
		[undefined, [
			['await', {"head":"<meta><meta name=\"false\">","body":"<b>-0</b><div><b>-0</b><span></span><span></span></div><b>false/</b><i>1</i>","html":"<b>-0</b><div><b>-0</b><span></span><span></span></div><b>false/</b><i>1</i>","script":null,"hashes":[]}],
			['await', {"head":"<meta><meta name=\"false\">","body":"<b>-0</b><div><b>-0</b><span></span><span></span></div><b>false/</b><i>1</i>","html":"<b>-0</b><div><b>-0</b><span></span><span></span></div><b>false/</b><i>1</i>","script":null,"hashes":[]}]
		]],
		[{ props: { p: undefined, q: 0 }, idPrefix: '', csp: {} }, [
			['await', {"head":"<meta><meta name=\"false\">","body":"<b>-0</b><div><b>-0</b><span></span><span></span></div><b>false/</b><i>1</i>","html":"<b>-0</b><div><b>-0</b><span></span><span></span></div><b>false/</b><i>1</i>","script":null,"hashes":[]}],
			['await', {"head":"<meta><meta name=\"false\">","body":"<b>-0</b><div><b>-0</b><span></span><span></span></div><b>false/</b><i>1</i>","html":"<b>-0</b><div><b>-0</b><span></span><span></span></div><b>false/</b><i>1</i>","script":null,"hashes":[]}]
		]],
		[{ props: { p: 0, x: true }, csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}],
		[{ props: { p: 3, q: 3, x: '<&' }, csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}],
		[{ props: { p: 's', q: '<&', x: '<&' }, csp: { hash: true } }, [
			['await', {"head":"<meta name=\"s\"><meta name=\"false\">","body":"<b>-&lt;&amp;</b><div><b>-&lt;&amp;</b><span></span><span title=\"s\"></span></div><b>false/</b><i>1</i>","html":"<b>-&lt;&amp;</b><div><b>-&lt;&amp;</b><span></span><span title=\"s\"></span></div><b>false/</b><i>1</i>","script":null,"hashes":[]}],
			['await', {"head":"<meta name=\"s\"><meta name=\"false\">","body":"<b>-&lt;&amp;</b><div><b>-&lt;&amp;</b><span></span><span title=\"s\"></span></div><b>false/</b><i>1</i>","html":"<b>-&lt;&amp;</b><div><b>-&lt;&amp;</b><span></span><span title=\"s\"></span></div><b>false/</b><i>1</i>","script":null,"hashes":[]}]
		]]
	])
});
