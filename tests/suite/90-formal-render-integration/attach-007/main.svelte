<script>
	import { createAttachmentKey } from 'svelte/attachments';
	import Child from './Child.svelte';
	import { fn } from './fns.js';
	const c0 = fn('c0', 0);
	const K = [createAttachmentKey(), createAttachmentKey(), createAttachmentKey()];
	const states = [
		() => ({ 'data-x': 0, [K[0]]: null, [K[1]]: false, [K[2]]: fn('s2', 0) }),
		() => ({ 'data-x': 0, [K[0]]: null, [K[1]]: fn('s1', 0), [K[2]]: fn('s2', 0) }),
		() => ({ 'data-x': 0, [K[1]]: fn('s1', 2), [K[2]]: fn('s2', 1) }),
		() => ({ 'data-x': 0, [K[1]]: fn('s1', 2), [K[2]]: fn('s2', 1) }),
		() => ({ 'data-x': 1, [K[0]]: fn('s0', 1), [K[1]]: fn('s1', 2), [K[2]]: fn('s2', 1) }),
		() => ({ 'data-x': 1, [K[0]]: fn('s0', 1), [K[1]]: fn('s1', 2), [K[2]]: fn('s2', 0) })
	];
	let i = $state(0);
	const x = $derived(states[i]()['data-x']);
	const obj = $derived(states[i]());
</script>

<button onclick={() => i++}>next</button>
<Child {x} {@attach c0} />
<span {...obj}></span>
