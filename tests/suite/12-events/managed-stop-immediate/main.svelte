<script>
	import { on } from 'svelte/events';
	let { method } = $props();
	let a, b;
	$effect(() => {
		const offs = [
			on(a, 'click', (e) => (console.log('a1'), e.stopPropagation())),
			on(a, 'click', () => console.log('a2')),
			on(b, 'click', (e) => (console.log('b1'), e.stopImmediatePropagation())),
			on(b, 'click', () => console.log('b2'))
		];
		return () => offs.forEach((off) => off());
	});
</script>

<div bind:this={a} onclick={() => console.log('a onclick')}><button>a</button></div>
<div bind:this={b} onclick={() => console.log('b onclick')}><button>b</button></div>
