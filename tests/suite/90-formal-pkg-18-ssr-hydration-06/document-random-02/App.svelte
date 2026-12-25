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

{#if s}<div id="e0" title={s}><div id="e1" title={s} onclick={() => hit('e1')}><button id="e2" title={s} onclick={() => hit('e2')}>{s}</button><button id="e3" title={s} onclick={() => hit('e3')}>w</button></div><div id="e4" onclick={() => hit('e4')}><button id="e5" onclick={() => hit('e5')}>{s}</button><button id="e6" onclick={() => hit('e6')}>b&#32;{s}</button><span id="e7" title={s} onclick={() => hit('e7')}>a&#32;{s}</span></div></div>{:else}<span id="e8" title={s} onclick={() => hit('e8')}>{s}</span>{/if}
