<script>
	import { called, promise } from './lib.js';
</script>

<svelte:boundary><b>{await promise('one', true, 'one')}</b>{#if await promise('x', true, 'x')}two{/if}<svelte:boundary>{await 'three'}</svelte:boundary>{#snippet failed(v14, v15)}<i>no {v14} {called(v15)}</i>{/snippet}</svelte:boundary>end
