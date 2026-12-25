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

{#if s === 'q'}{#key s}<span id="e0">{s}</span>{#if s === 'q'}<button id="e1" title={s} onclick={() => hit('e1')}>w</button>{:else}<button id="e2" onclick={() => hit('e2')}>b&#32;{s}</button><span id="e3" onclick={() => hit('e3')}>{s}</span><span id="e4" title={s} onclick={() => hit('e4')}>a&#32;{s}</span>{/if}{/key}{/if}
