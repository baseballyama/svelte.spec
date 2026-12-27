<script>
	const initial = (value) => value;
	let xs = $state(initial([3, 5]));
	let on = $state(initial(true));
	const log = (label, value) => {
		console.log(label);
		return value;
	};
</script>

<button onclick={() => { xs = [xs[0] + 1, 7, 9]; }}>xs</button><button onclick={() => { on = !on; }}>on</button>{#each xs as x, i}<i>{s}|{c}|{x}</i>{const c = log('c', x * 10)}{let s = $state(log('s', c + i))}<button onclick={() => { s = s + 1; }}>s</button>{/each}{#if on}{let t = $state(log('t', xs[0]))}<button onclick={() => { t = t * 2; }}>t</button><b>{t}</b>{:else}{const t = log('u', 'off')}<b>{t}</b>{/if}
