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

<div id="e0" onclick={() => hit('e0')}><div id="e1"><span id="e2" title={s} onclick={() => hit('e2')}>b&#32;{s}</span></div>{#each s.length > 2 ? ['x', 'y', 'z'] : ['z', 'x'] as x}<div id={'e3' + x} onclick={() => hit('e3' + x)}><span id={'e4' + x} title={s}>w</span><button id={'e5' + x} onclick={() => hit('e5' + x)}>{x}</button><span id={'e6' + x} onclick={() => hit('e6' + x)}>{x}</span></div>{:else}<button id="e7" onclick={() => hit('e7')}>{s}</button>{/each}</div>
