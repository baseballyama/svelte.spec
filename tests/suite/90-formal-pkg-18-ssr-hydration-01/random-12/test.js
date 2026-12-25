import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.html-alias', 'api.render.props', 'api.render.props-default', 'api.render.result', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component without asynchronous work gives what the model says (seed 12, without async mode)",
	kind: 'runtime',
	modes: ['server'],
	testServer: (ctx) => runSessions(ctx, [
		[undefined, [
			['await', {"head":"","body":"<b>-3</b><span title=\"3\">false</span><em>1</em><i>1</i>","html":"<b>-3</b><span title=\"3\">false</span><em>1</em><i>1</i>","script":null,"hashes":[]}],
			['await', {"head":"","body":"<b>-3</b><span title=\"3\">false</span><em>1</em><i>1</i>","html":"<b>-3</b><span title=\"3\">false</span><em>1</em><i>1</i>","script":null,"hashes":[]}]
		]],
		[{}, [
			['body', "<b>-3</b><span title=\"3\">false</span><em>1</em><i>1</i>"],
			['body', "<b>-3</b><span title=\"3\">false</span><em>1</em><i>1</i>"],
			['html', "<b>-3</b><span title=\"3\">false</span><em>1</em><i>1</i>"]
		]],
		[undefined, [
			['head', ""],
			['head', ""],
			['head', ""]
		]],
		[{ props: { x: '' } }, [
			['await', {"head":"","body":"<b>-3</b><span title=\"3\">false</span><em>1</em><i>1</i>","html":"<b>-3</b><span title=\"3\">false</span><em>1</em><i>1</i>","script":null,"hashes":[]}],
			['await', {"head":"","body":"<b>-3</b><span title=\"3\">false</span><em>1</em><i>1</i>","html":"<b>-3</b><span title=\"3\">false</span><em>1</em><i>1</i>","script":null,"hashes":[]}]
		]],
		[{ props: { q: true, x: undefined }, csp: {} }, [
			['head', ""],
			['html', "<b>-true</b><span title=\"3\">false</span><em>1</em><i>1</i>"],
			['body', "<b>-true</b><span title=\"3\">false</span><em>1</em><i>1</i>"]
		]],
		[undefined, [
			['body', "<b>-3</b><span title=\"3\">false</span><em>1</em><i>1</i>"],
			['head', ""],
			['body', "<b>-3</b><span title=\"3\">false</span><em>1</em><i>1</i>"]
		]]
	])
});
