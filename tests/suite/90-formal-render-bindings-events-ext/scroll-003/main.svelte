<script>
	import { spy_scroll } from './scroll-spy.js';
	// window.scrollY is a getter installed here, with the initial position; the test restores it
	const P = (globalThis.__scroll = { pos: 0, saved: Object.getOwnPropertyDescriptor(window, 'scrollY') });
	Object.defineProperty(window, 'scrollY', { configurable: true, get: () => P.pos });
	let y = $state(5);
	$effect(() => spy_scroll());
	const steps = [
		() => { y = 0; },
		() => { y = 25; },
		() => { y = 25; },
	];
	let step = 0;
</script>

<svelte:window bind:scrollY={y} />
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(y)}</output>
