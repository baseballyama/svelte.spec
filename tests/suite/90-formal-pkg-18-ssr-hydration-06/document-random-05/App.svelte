<script>
	let s = $state('a');
	const hits = [];
	function hit(id) {
		hits.push(id);
		s += id;
	}
	export const set = (v) => (s = v);
	export const get = () => s;
	export const take = () => hits.splice(0);
</script>

<div id="e0" title={s} onclick={() => hit('e0')}><span id="e1" title={s} onclick={() => hit('e1')}>{s}</span>{#each s.length > 2 ? ['x', 'y', 'z'] : ['z', 'x'] as x (x)}{#key s}<button id={'e2' + x} onclick={() => hit('e2' + x)}>u&#32;</button><button id={'e3' + x} title={x} onclick={() => hit('e3' + x)}>b&#32;{x}</button>{/key}{/each}</div>
