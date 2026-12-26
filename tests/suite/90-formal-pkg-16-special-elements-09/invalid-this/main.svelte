<script>
	import { take } from './page.js';

	let v0 = 5;
	let v1 = -1;
	let v2 = true;
	let v3 = ['div'];
	let ok0 = 0;
	let ok1 = '';
	let ok2 = null;
	let ok3 = 'div';
	let show = $state.raw(false);
	let x = 'x';

	export function set(values) {
		if ('show' in values) show = values.show;
	}

	export const list = (target) => take({}, target);
</script>

<svelte:boundary><b>content</b><svelte:element this={v0}>t</svelte:element>{#snippet failed(error)}v0 failed{/snippet}</svelte:boundary><svelte:boundary><b>content</b><svelte:element this={v1}>t</svelte:element>{#snippet failed(error)}v1 failed{/snippet}</svelte:boundary><svelte:boundary><b>content</b><svelte:element this={v2}>t</svelte:element>{#snippet failed(error)}v2 failed{/snippet}</svelte:boundary><svelte:boundary><b>content</b><svelte:element this={v3}>t</svelte:element>{#snippet failed(error)}v3 failed{/snippet}</svelte:boundary><svelte:element this={ok0}></svelte:element><svelte:element this={ok1}></svelte:element><svelte:element this={ok2}></svelte:element><svelte:element this={ok3}>ok</svelte:element><svelte:boundary>{#if show}<i><svelte:element this={v0}></svelte:element></i>{/if}{#snippet failed(error)}later failed{/snippet}</svelte:boundary>
