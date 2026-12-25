import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.csp-invalid', 'api.render.html-alias', 'api.render.props', 'api.render.props-default', 'api.render.result', 'api.render.sync-mode-await', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component without asynchronous work gives what the model says (seed 13, without async mode)",
	kind: 'runtime',
	modes: ['server'],
	testServer: (ctx) => runSessions(ctx, [
		[{}, [
			['await', {"head":"<meta name=\"3\"><meta name=\"3\"><meta name=\"3\"><meta name=\"false\">","body":"<p>-false</p><b>-</b><p>1-false</p><span>3</span><b>3/</b><b>-</b><p>2-false</p><span>3</span><b>3/</b><b>-</b><p>3-false</p><span>3</span><b>3/</b><b>false/</b>","html":"<p>-false</p><b>-</b><p>1-false</p><span>3</span><b>3/</b><b>-</b><p>2-false</p><span>3</span><b>3/</b><b>-</b><p>3-false</p><span>3</span><b>3/</b><b>false/</b>","script":null,"hashes":[]}],
			['head', "<meta name=\"3\"><meta name=\"3\"><meta name=\"3\"><meta name=\"false\">"],
			['body', "<p>-false</p><b>-</b><p>1-false</p><span>3</span><b>3/</b><b>-</b><p>2-false</p><span>3</span><b>3/</b><b>-</b><p>3-false</p><span>3</span><b>3/</b><b>false/</b>"],
			['head', "<meta name=\"3\"><meta name=\"3\"><meta name=\"3\"><meta name=\"false\">"]
		]],
		[undefined, [
			['await', {"head":"<meta name=\"3\"><meta name=\"3\"><meta name=\"3\"><meta name=\"false\">","body":"<p>-false</p><b>-</b><p>1-false</p><span>3</span><b>3/</b><b>-</b><p>2-false</p><span>3</span><b>3/</b><b>-</b><p>3-false</p><span>3</span><b>3/</b><b>false/</b>","html":"<p>-false</p><b>-</b><p>1-false</p><span>3</span><b>3/</b><b>-</b><p>2-false</p><span>3</span><b>3/</b><b>-</b><p>3-false</p><span>3</span><b>3/</b><b>false/</b>","script":null,"hashes":[]}],
			['head', "<meta name=\"3\"><meta name=\"3\"><meta name=\"3\"><meta name=\"false\">"],
			['html', "<p>-false</p><b>-</b><p>1-false</p><span>3</span><b>3/</b><b>-</b><p>2-false</p><span>3</span><b>3/</b><b>-</b><p>3-false</p><span>3</span><b>3/</b><b>false/</b>"],
			['body', "<p>-false</p><b>-</b><p>1-false</p><span>3</span><b>3/</b><b>-</b><p>2-false</p><span>3</span><b>3/</b><b>-</b><p>3-false</p><span>3</span><b>3/</b><b>false/</b>"]
		]],
		[{}, [
			['head', "<meta name=\"3\"><meta name=\"3\"><meta name=\"3\"><meta name=\"false\">"],
			['head', "<meta name=\"3\"><meta name=\"3\"><meta name=\"3\"><meta name=\"false\">"],
			['html', "<p>-false</p><b>-</b><p>1-false</p><span>3</span><b>3/</b><b>-</b><p>2-false</p><span>3</span><b>3/</b><b>-</b><p>3-false</p><span>3</span><b>3/</b><b>false/</b>"],
			['await', {"head":"<meta name=\"3\"><meta name=\"3\"><meta name=\"3\"><meta name=\"false\">","body":"<p>-false</p><b>-</b><p>1-false</p><span>3</span><b>3/</b><b>-</b><p>2-false</p><span>3</span><b>3/</b><b>-</b><p>3-false</p><span>3</span><b>3/</b><b>false/</b>","html":"<p>-false</p><b>-</b><p>1-false</p><span>3</span><b>3/</b><b>-</b><p>2-false</p><span>3</span><b>3/</b><b>-</b><p>3-false</p><span>3</span><b>3/</b><b>false/</b>","script":null,"hashes":[]}]
		]],
		[{ idPrefix: '', csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}],
		[{ props: { p: '', q: '<&' }, idPrefix: 'a' }, [
			['body', "<p>-false</p><b>-</b><p>1-false</p><span></span><b>/</b><b>-</b><p>2-false</p><span></span><b>/</b><b>-</b><p>3-false</p><span></span><b>/</b><b>false/</b>"],
			['head', "<meta name=\"\"><meta name=\"\"><meta name=\"\"><meta name=\"false\">"],
			['html', "<p>-false</p><b>-</b><p>1-false</p><span></span><b>/</b><b>-</b><p>2-false</p><span></span><b>/</b><b>-</b><p>3-false</p><span></span><b>/</b><b>false/</b>"],
			['await', {"head":"<meta name=\"\"><meta name=\"\"><meta name=\"\"><meta name=\"false\">","body":"<p>-false</p><b>-</b><p>1-false</p><span></span><b>/</b><b>-</b><p>2-false</p><span></span><b>/</b><b>-</b><p>3-false</p><span></span><b>/</b><b>false/</b>","html":"<p>-false</p><b>-</b><p>1-false</p><span></span><b>/</b><b>-</b><p>2-false</p><span></span><b>/</b><b>-</b><p>3-false</p><span></span><b>/</b><b>false/</b>","script":null,"hashes":[]}]
		]],
		[{ props: { p: '<&', q: null, x: true } }, [
			['await', {"head":"<meta name=\"&lt;&amp;\"><meta name=\"fallback\"><meta name=\"&lt;&amp;\"><meta name=\"fallback\"><meta name=\"&lt;&amp;\"><meta name=\"fallback\"><meta name=\"false\">","body":"<p>-false</p><b>-true</b><p>1-false</p><span>&lt;&amp;</span><b>&lt;&amp;/</b><p>-true</p><b>fallback/</b><b>-true</b><p>2-false</p><span>&lt;&amp;</span><b>&lt;&amp;/</b><p>-true</p><b>fallback/</b><b>-true</b><p>3-false</p><span>&lt;&amp;</span><b>&lt;&amp;/</b><p>-true</p><b>fallback/</b><b>false/</b>","html":"<p>-false</p><b>-true</b><p>1-false</p><span>&lt;&amp;</span><b>&lt;&amp;/</b><p>-true</p><b>fallback/</b><b>-true</b><p>2-false</p><span>&lt;&amp;</span><b>&lt;&amp;/</b><p>-true</p><b>fallback/</b><b>-true</b><p>3-false</p><span>&lt;&amp;</span><b>&lt;&amp;/</b><p>-true</p><b>fallback/</b><b>false/</b>","script":null,"hashes":[]}],
			['body', "<p>-false</p><b>-true</b><p>1-false</p><span>&lt;&amp;</span><b>&lt;&amp;/</b><p>-true</p><b>fallback/</b><b>-true</b><p>2-false</p><span>&lt;&amp;</span><b>&lt;&amp;/</b><p>-true</p><b>fallback/</b><b>-true</b><p>3-false</p><span>&lt;&amp;</span><b>&lt;&amp;/</b><p>-true</p><b>fallback/</b><b>false/</b>"],
			['body', "<p>-false</p><b>-true</b><p>1-false</p><span>&lt;&amp;</span><b>&lt;&amp;/</b><p>-true</p><b>fallback/</b><b>-true</b><p>2-false</p><span>&lt;&amp;</span><b>&lt;&amp;/</b><p>-true</p><b>fallback/</b><b>-true</b><p>3-false</p><span>&lt;&amp;</span><b>&lt;&amp;/</b><p>-true</p><b>fallback/</b><b>false/</b>"],
			['body', "<p>-false</p><b>-true</b><p>1-false</p><span>&lt;&amp;</span><b>&lt;&amp;/</b><p>-true</p><b>fallback/</b><b>-true</b><p>2-false</p><span>&lt;&amp;</span><b>&lt;&amp;/</b><p>-true</p><b>fallback/</b><b>-true</b><p>3-false</p><span>&lt;&amp;</span><b>&lt;&amp;/</b><p>-true</p><b>fallback/</b><b>false/</b>"]
		]]
	])
});
