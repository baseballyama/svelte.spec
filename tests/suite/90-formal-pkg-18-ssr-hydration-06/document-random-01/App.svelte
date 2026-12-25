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

{#each s.length > 2 ? ['x', 'y', 'z'] : ['z', 'x'] as x}{#if s === 'q'}<span id={'e0' + x}>a&#32;{s}</span><span id={'e1' + x}>a&#32;{s}</span><div id={'e2' + x}><span id={'e3' + x} onclick={() => hit('e3' + x)}>{s}</span><span id={'e4' + x}>{s}</span></div>{/if}{/each}
