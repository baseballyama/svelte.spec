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

<div id="e0" title={s} onclick={() => hit('e0')}><span id="e1" title={s}>{s}</span><div id="e2" title={s}><span id="e3">{s}</span></div></div><button id="e4" onclick={() => hit('e4')}>{s}</button>
