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

{#key s}<span id="e0" title={s} onclick={() => hit('e0')}>a&#32;{s}</span>{#each s === 'q' ? [] : ['x', 'y'] as x}<button id={'e1' + x} title={x} onclick={() => hit('e1' + x)}>b&#32;{s}</button>{/each}{#if s.length > 2}<span id="e2" title={s}>u&#32;</span><div id="e3" title={s}><button id="e4" onclick={() => hit('e4')}>a&#32;{s}</button><button id="e5" title={s} onclick={() => hit('e5')}>b&#32;{s}</button></div>{/if}{/key}
