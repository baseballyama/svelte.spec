<script lang="ts">
	import Child from './Child.svelte';
	let e = '';
	function f() {}
	import type { onkeydown } from './Child.svelte';
</script>

<button onclick={onclick as any}>a</button>
<button onclick={onclick!}>a</button>
<button onclick={((onclick as any) satisfies any)}>a</button>
<button {onkeydown}>a</button>
