<script>
	let o = $state.raw({ v: 1 });
	const steps = [
		() => {  },
		() => { o = { v: 2 }; },
		() => { o = null; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p>a</p><b>b</b>
<svelte:boundary><style>p { color: rgb(1, 1, 1); } {o.v}</style><i>{o.v}</i>{#snippet failed()}<style>b { color: rgb(2, 2, 2); } {failed}</style>{/snippet}</svelte:boundary>
