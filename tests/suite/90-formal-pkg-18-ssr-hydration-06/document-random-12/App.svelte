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

<div id="e0" onclick={() => hit('e0')}><div id="e1" title={s}><div id="e2" onclick={() => hit('e2')}><span id="e3" title={s}>a&#32;{s}</span></div><button id="e4" onclick={() => hit('e4')}>b&#32;{s}</button><span id="e5" title={s} onclick={() => hit('e5')}>b&#32;{s}</span></div><span id="e6" onclick={() => hit('e6')}>a&#32;{s}</span><button id="e7" title={s} onclick={() => hit('e7')}>b&#32;{s}</button></div>
