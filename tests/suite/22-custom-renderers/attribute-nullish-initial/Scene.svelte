<svelte:options customRenderer="./renderer.js" />
<script>
	let u = $state(undefined);
	let n = $state(null);
	export function set(v) { u = v; n = v; }
</script>
<a hidden={u} title={n}></a>
<b {...{ x: u, y: n }}></b>
