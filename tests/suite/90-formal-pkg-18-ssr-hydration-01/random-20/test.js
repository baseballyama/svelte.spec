import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.html-alias', 'api.render.props', 'api.render.props-default', 'api.render.result', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component without asynchronous work gives what the model says (seed 20, without async mode)",
	kind: 'runtime',
	modes: ['server'],
	testServer: (ctx) => runSessions(ctx, [
		[{ props: {} }, [
			['html', "<p>-</p><div><p>s-s</p><div><b>-s</b></div><span></span></div><i>1</i>"],
			['body', "<p>-</p><div><p>s-s</p><div><b>-s</b></div><span></span></div><i>1</i>"],
			['head', ""]
		]],
		[{ props: { p: 's', x: true }, csp: {} }, [
			['html', "<p>true-</p><div><p>s-s</p><div><b>s-s</b></div><span></span></div><i>1</i>"],
			['html', "<p>true-</p><div><p>s-s</p><div><b>s-s</b></div><span></span></div><i>1</i>"],
			['html', "<p>true-</p><div><p>s-s</p><div><b>s-s</b></div><span></span></div><i>1</i>"]
		]],
		[undefined, [
			['await', {"head":"","body":"<p>-</p><div><p>s-s</p><div><b>-s</b></div><span></span></div><i>1</i>","html":"<p>-</p><div><p>s-s</p><div><b>-s</b></div><span></span></div><i>1</i>","script":null,"hashes":[]}],
			['await', {"head":"","body":"<p>-</p><div><p>s-s</p><div><b>-s</b></div><span></span></div><i>1</i>","html":"<p>-</p><div><p>s-s</p><div><b>-s</b></div><span></span></div><i>1</i>","script":null,"hashes":[]}]
		]],
		[undefined, [
			['body', "<p>-</p><div><p>s-s</p><div><b>-s</b></div><span></span></div><i>1</i>"],
			['html', "<p>-</p><div><p>s-s</p><div><b>-s</b></div><span></span></div><i>1</i>"],
			['html', "<p>-</p><div><p>s-s</p><div><b>-s</b></div><span></span></div><i>1</i>"]
		]],
		[{ props: { p: 3, q: null } }, [
			['html', "<p>-</p><div><p>-</p><div><b>3-</b></div><span></span></div><i>1</i>"],
			['html', "<p>-</p><div><p>-</p><div><b>3-</b></div><span></span></div><i>1</i>"],
			['body', "<p>-</p><div><p>-</p><div><b>3-</b></div><span></span></div><i>1</i>"]
		]],
		[{ props: { p: undefined, q: null } }, [
			['await', {"head":"","body":"<p>-</p><div><p>-</p><div><b>-</b></div><span></span></div><i>1</i>","html":"<p>-</p><div><p>-</p><div><b>-</b></div><span></span></div><i>1</i>","script":null,"hashes":[]}],
			['await', {"head":"","body":"<p>-</p><div><p>-</p><div><b>-</b></div><span></span></div><i>1</i>","html":"<p>-</p><div><p>-</p><div><b>-</b></div><span></span></div><i>1</i>","script":null,"hashes":[]}]
		]]
	])
});
