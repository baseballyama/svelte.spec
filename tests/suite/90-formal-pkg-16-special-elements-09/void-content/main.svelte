<script>
	import { take } from './page.js';

	let hr = 'hr';
	let none = null;
	let show = $state.raw(false);

	export function set(values) {
		if ('show' in values) show = values.show;
	}

	export const list = (target) => take({}, target);
</script>

<svelte:element this={'br'}>x</svelte:element><svelte:element this={hr}><!-- comment --></svelte:element><svelte:element this={'input'}><b><svelte:element this={'img'}>y</svelte:element></b></svelte:element><svelte:element this={'br'}></svelte:element><svelte:element this={'div'}>z<svelte:element this={'wbr'}>y</svelte:element></svelte:element><svelte:element this={none}>n</svelte:element>{#if show}<svelte:element this={'embed'}>e</svelte:element>{/if}
