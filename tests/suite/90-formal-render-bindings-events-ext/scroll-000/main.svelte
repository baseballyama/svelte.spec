<script>
	import { spy_scroll } from './scroll-spy.js';
	// window.scrollY is a getter installed here, with the initial position; the test restores it
	const P = (globalThis.__scroll = { pos: 120, saved: Object.getOwnPropertyDescriptor(window, 'scrollY') });
	Object.defineProperty(window, 'scrollY', { configurable: true, get: () => P.pos });
	let y = $state(0);
	$effect(() => spy_scroll());
	const steps = [
		() => { y = 300; },
		() => { y = 300; },
		() => { y = 10; },
		() => { y = 300; },
	];
	let step = 0;
</script>

<svelte:window bind:scrollY={y} />
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(y)}</output>
