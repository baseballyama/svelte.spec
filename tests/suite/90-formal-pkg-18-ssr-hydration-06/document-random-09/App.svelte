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

<div id="e0" title={s}><div id="e1"><div id="e2" onclick={() => hit('e2')}><span id="e3" title={s} onclick={() => hit('e3')}>a&#32;{s}</span><button id="e4" onclick={() => hit('e4')}>{s}</button><span id="e5" title={s} onclick={() => hit('e5')}>w</span></div>{#if s === 'q'}<button id="e6" title={s} onclick={() => hit('e6')}>{s}</button><button id="e7" onclick={() => hit('e7')}>u&#32;</button>{:else}<span id="e8" title={s} onclick={() => hit('e8')}>b&#32;{s}</span>{/if}</div></div>
