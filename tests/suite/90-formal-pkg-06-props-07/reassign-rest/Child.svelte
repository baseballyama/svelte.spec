<script>
	let { a, ...rest } = $props();
	const alias = rest;
	const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);
	const attempt = (f) => { try { f(); } catch (e) { console.log(JSON.stringify(e instanceof TypeError ? 'TypeError' : e.message.split('\n')[0])); } };
	const acts = [
		() => { console.log(show(rest["x"])); rest = {"x":"new","n":"new"}; console.log(show(rest["x"])); console.log(show(Object.keys(rest))); console.log(show(alias["x"])); console.log(show(Object.keys(alias))); },
		() => { attempt(() => { rest["x"] = "written"; }); console.log(show(rest["x"])); console.log(show(alias["x"])); },
		() => { rest = {"x":"newer"}; console.log(show(rest["x"])); console.log(show(rest["n"])); console.log(show(alias["n"])); }
	];
	export function act() {
		acts.shift()();
	}
</script>

<p>{show(Object.keys(rest))}</p>
<p>{show(rest["x"])}</p>
<p>{show(rest["n"])}</p>
<p>{show(alias["n"])}</p>
<p>{show(alias["x"])}</p>
