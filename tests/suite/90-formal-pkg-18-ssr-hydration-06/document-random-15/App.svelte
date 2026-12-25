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

{#each s === 'q' ? [] : ['x', 'y'] as x (x)}<button id={'e0' + x} onclick={() => hit('e0' + x)}>{x}</button>{/each}<div id="e1">{#key s}{#if s}<span id="e2" onclick={() => hit('e2')}>b&#32;{s}</span><button id="e3" onclick={() => hit('e3')}>b&#32;{s}</button>{:else}<span id="e4" title={s}>t</span><span id="e5" title={s}>u&#32;</span>{/if}{/key}</div>
