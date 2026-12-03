<script>
	import { createAttachmentKey } from 'svelte/attachments';
	import Child from './Child.svelte';
	import { fn } from './fns.js';
	const c0 = fn('c0', 1);
	const c1 = false;
	const c2 = fn('c2', 0);
	const K = [createAttachmentKey(), createAttachmentKey()];
	const states = [
		() => ({ 'data-x': 0, [K[0]]: undefined, [K[1]]: fn('s1', 1) }),
		() => ({ 'data-x': 1, [K[0]]: undefined, [K[1]]: fn('s1', 2) }),
		() => ({ 'data-x': 1, [K[0]]: fn('s0', 1), [K[1]]: fn('s1', 2) }),
		() => ({ 'data-x': 1, [K[0]]: fn('s0', 1), [K[1]]: fn('s1', 1) })
	];
	let i = $state(0);
	const x = $derived(states[i]()['data-x']);
	const obj = $derived(states[i]());
</script>

<button onclick={() => i++}>next</button>
<Child {x} {@attach c0} {@attach c1} {@attach c2} />
<span {...obj}></span>
