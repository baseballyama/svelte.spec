<script>
	import { createAttachmentKey } from 'svelte/attachments';
	import Child from './Child.svelte';
	import { fn } from './fns.js';
	const c0 = fn('c0', 2);
	const c1 = fn('c1', 1);
	const c2 = false;
	const K = [createAttachmentKey(), createAttachmentKey()];
	const states = [
		() => ({ 'data-x': 0, [K[0]]: fn('s0', 2), [K[1]]: false }),
		() => ({ 'data-x': 0, [K[1]]: fn('s1', 2) }),
		() => ({ 'data-x': 1, [K[1]]: '' }),
		() => ({ 'data-x': 2, [K[1]]: fn('s1', 2) })
	];
	let i = $state(0);
	const x = $derived(states[i]()['data-x']);
	const obj = $derived(states[i]());
</script>

<button onclick={() => i++}>next</button>
<Child {x} {@attach c0} {@attach c1} {@attach c2} />
<span {...obj}></span>
