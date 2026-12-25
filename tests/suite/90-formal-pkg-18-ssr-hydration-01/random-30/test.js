import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.html-alias', 'api.render.html-deprecated', 'api.render.props', 'api.render.result', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component without asynchronous work gives what the model says (seed 30, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { p: '', q: undefined, x: null } }, [
			['body', "<p>-</p><div><b>false-</b></div><em>2</em><i>1</i>"],
			['body', "<p>-</p><div><b>false-</b></div><em>2</em><i>1</i>"],
			['html', "<p>-</p><div><b>false-</b></div><em>2</em><i>1</i>"]
		]],
		[{ props: { p: '<&', q: '' } }, [
			['head', ""],
			['body', "<p>&lt;&amp;-</p><div><b>false-&lt;&amp;</b></div><em>2</em><i>1</i>"],
			['html', "<p>&lt;&amp;-</p><div><b>false-&lt;&amp;</b></div><em>2</em><i>1</i>"]
		]],
		[{ props: { q: true }, csp: { nonce: '', hash: true } }, [
			['body', "<p>&lt;&amp;-true</p><div><b>false-&lt;&amp;</b><b>&lt;&amp;-true</b><b>x-x</b><span title=\"&lt;&amp;\">false</span><em>1</em><b>y-y</b><span title=\"&lt;&amp;\">false</span><em>1</em></div><em>2</em><i>1</i>"],
			['body', "<p>&lt;&amp;-true</p><div><b>false-&lt;&amp;</b><b>&lt;&amp;-true</b><b>x-x</b><span title=\"&lt;&amp;\">false</span><em>1</em><b>y-y</b><span title=\"&lt;&amp;\">false</span><em>1</em></div><em>2</em><i>1</i>"],
			['body', "<p>&lt;&amp;-true</p><div><b>false-&lt;&amp;</b><b>&lt;&amp;-true</b><b>x-x</b><span title=\"&lt;&amp;\">false</span><em>1</em><b>y-y</b><span title=\"&lt;&amp;\">false</span><em>1</em></div><em>2</em><i>1</i>"]
		]],
		[{ props: { p: '<&', q: '', x: true }, csp: { hash: true } }, [
			['head', ""],
			['head', ""],
			['body', "<p>&lt;&amp;-</p><div><b>false-&lt;&amp;</b></div><em>2</em><i>1</i>"]
		]],
		[{ props: { p: true, q: 3, x: '<&' }, csp: { nonce: 'n0' } }, [
			['html', "<p>true-3</p><div><b>true-true</b><b>true-3</b><b>x-x</b><span title=\"true\">true</span><em>1</em><b>y-y</b><span title=\"true\">true</span><em>1</em></div><em>1</em><i>1</i>"],
			['body', "<p>true-3</p><div><b>true-true</b><b>true-3</b><b>x-x</b><span title=\"true\">true</span><em>1</em><b>y-y</b><span title=\"true\">true</span><em>1</em></div><em>1</em><i>1</i>"],
			['html', "<p>true-3</p><div><b>true-true</b><b>true-3</b><b>x-x</b><span title=\"true\">true</span><em>1</em><b>y-y</b><span title=\"true\">true</span><em>1</em></div><em>1</em><i>1</i>"]
		]],
		[{ props: { p: 3, q: 3 }, csp: {} }, [
			['await', {"head":"","body":"<p>3-3</p><div><b>false-3</b><b>3-3</b><b>x-x</b><span title=\"3\">false</span><em>1</em><b>y-y</b><span title=\"3\">false</span><em>1</em></div><em>2</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"","body":"<p>3-3</p><div><b>false-3</b><b>3-3</b><b>x-x</b><span title=\"3\">false</span><em>1</em><b>y-y</b><span title=\"3\">false</span><em>1</em></div><em>2</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]]
	])
});
