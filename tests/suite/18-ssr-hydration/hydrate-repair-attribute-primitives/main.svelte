<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { values = {}, spread = {} } = $props();
	export const api = { hydrate, mount, unmount, flushSync, Self };
</script>

<div
	data-same={values.same}
	data-nan={values.nan}
	data-large={values.large}
	data-yes={values.yes}
	data-no={values.no}
	aria-hidden={values.ariaHidden}
	data-decimal={values.decimal}
	data-zero={values.zero}
	aria-checked={values.ariaChecked}
	data-empty={values.empty}
	aria-rowindex={values.rowindex}
	data-null={values.null}
	data-undefined={values.undefined}
	data-object={values.object}
	data-unicode={values.unicode}
	draggable={values.draggable}
></div>
<button {...spread}>b</button>
