<script>
	let props = $props();
	const alias = props;
	const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);
	const attempt = (f) => { try { f(); } catch (e) { console.log(JSON.stringify(e instanceof TypeError ? 'TypeError' : e.message.split('\n')[0])); } };
	const acts = [
		() => { console.log(show(props["x"])); props = {"x":"new","n":"new"}; console.log(show(props["x"])); console.log(show(Object.keys(props))); console.log(show(alias["x"])); console.log(show(Object.keys(alias))); },
		() => { attempt(() => { props["x"] = "written"; }); console.log(show(props["x"])); console.log(show(alias["x"])); },
		() => { props = {"x":"newer"}; console.log(show(props["x"])); console.log(show(props["n"])); console.log(show(alias["n"])); }
	];
	export function act() {
		acts.shift()();
	}
</script>

<p>{show(Object.keys(props))}</p>
<p>{show(props["x"])}</p>
<p>{show(props["n"])}</p>
<p>{show(alias["n"])}</p>
<p>{show(alias["x"])}</p>
