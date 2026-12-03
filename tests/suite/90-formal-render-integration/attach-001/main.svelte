<script>
	import { createAttachmentKey } from 'svelte/attachments';
	import Child from './Child.svelte';
	import { fn } from './fns.js';
	const c0 = undefined;
	const c1 = fn('c1', 1);
	const c2 = fn('c2', 0);
	const K = [createAttachmentKey()];
	const states = [
		() => ({ 'data-x': 0, [K[0]]: fn('s0', 1) }),
		() => ({ 'data-x': 0, [K[0]]: fn('s0', 2) }),
		() => ({ 'data-x': 0, [K[0]]: fn('s0', 0) }),
		() => ({ 'data-x': 0, [K[0]]: fn('s0', 1) }),
		() => ({ 'data-x': 1, [K[0]]: fn('s0', 0) })
	];
	let i = $state(0);
	const x = $derived(states[i]()['data-x']);
	const obj = $derived(states[i]());
</script>

<button onclick={() => i++}>next</button>
<Child {x} {@attach c0} {@attach c1} {@attach c2} />
<span {...obj}></span>
