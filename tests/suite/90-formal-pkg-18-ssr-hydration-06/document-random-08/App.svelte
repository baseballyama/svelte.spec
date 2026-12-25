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

{#if s}<div id="e0" onclick={() => hit('e0')}><div id="e1" onclick={() => hit('e1')}><span id="e2" title={s}>w</span></div></div>{:else}{#key s}<div id="e3" onclick={() => hit('e3')}><span id="e4" title={s}>{s}</span><button id="e5" title={s} onclick={() => hit('e5')}>{s}</button><button id="e6" title={s} onclick={() => hit('e6')}>{s}</button></div>{/key}{/if}
