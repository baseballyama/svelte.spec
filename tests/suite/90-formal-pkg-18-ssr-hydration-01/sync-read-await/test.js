import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.result', 'api.render.thenable', 'async.ssr.sync-independent-step', 'async.ssr.sync-invalid'],
	description: "Reading a render result gives the output when the template reads no constant of an await expression in the script, and fails with await_invalid otherwise",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { p: 1 } }, [
			['head', ""],
			['body', "<p>1|Q!</p><b>Q</b><u>c</u><u>d</u>"],
			['html', "<p>1|Q!</p><b>Q</b><u>c</u><u>d</u>"],
			['body', "<p>1|Q!</p><b>Q</b><u>c</u><u>d</u>"]
		]],
		[{ props: { p: 1 } }, [
			['body', "<p>1|Q!</p><b>Q</b><u>c</u><u>d</u>"],
			['await', {"head":"","body":"<p>1|Q!</p><b>Q</b><u>c</u><u>d</u>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { p: 1 } }, [
			['then', {"head":"","body":"<p>1|Q!</p><b>Q</b><u>c</u><u>d</u>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['body', "<p>1|Q!</p><b>Q</b><u>c</u><u>d</u>"]
		]],
		[{ props: { p: 'P', q: 2 } }, [
			['head', ""],
			['body', "<p>P|2!</p><b>2</b><u>c</u><u>d</u>"],
			['html', "<p>P|2!</p><b>2</b><u>c</u><u>d</u>"],
			['body', "<p>P|2!</p><b>2</b><u>c</u><u>d</u>"]
		]],
		[{ props: { p: 'P', q: 2 } }, [
			['body', "<p>P|2!</p><b>2</b><u>c</u><u>d</u>"],
			['await', {"head":"","body":"<p>P|2!</p><b>2</b><u>c</u><u>d</u>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { p: 'P', q: 2 } }, [
			['then', {"head":"","body":"<p>P|2!</p><b>2</b><u>c</u><u>d</u>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['body', "<p>P|2!</p><b>2</b><u>c</u><u>d</u>"]
		]],
		[{ props: { q: 3 } }, [
			['head', {"error":"await_invalid"}],
			['body', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}],
			['body', {"error":"await_invalid"}]
		]],
		[{ props: { q: 3 } }, [
			['body', {"error":"await_invalid"}],
			['await', {"head":"","body":"<p>|3!</p><i>C</i><u>c</u><u>d</u>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { q: 3 } }, [
			['then', {"head":"","body":"<p>|3!</p><i>C</i><u>c</u><u>d</u>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['body', {"error":"await_invalid"}]
		]],
		[undefined, [
			['head', {"error":"await_invalid"}],
			['body', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}],
			['body', {"error":"await_invalid"}]
		]],
		[undefined, [
			['body', {"error":"await_invalid"}],
			['await', {"head":"","body":"<p>|Q!</p><i>C</i><u>c</u><u>d</u>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[undefined, [
			['then', {"head":"","body":"<p>|Q!</p><i>C</i><u>c</u><u>d</u>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['body', {"error":"await_invalid"}]
		]]
	])
});
