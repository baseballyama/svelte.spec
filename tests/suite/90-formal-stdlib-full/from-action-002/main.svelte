<script>
	import { fromAction } from 'svelte/attachments';
	let count = $state(0);
	let show = $state(true);
	const action = (node, arg) => {
		console.log('action');
		return { update: () => console.log('update'), destroy: () => console.log('destroy') };
	};
</script>

{#if show}<div {@attach fromAction(action, () => { console.log('fn'); return count; })}></div>{/if}
<button onclick={() => count++}>change</button>
<button onclick={() => (show = false)}>cleanup</button>
