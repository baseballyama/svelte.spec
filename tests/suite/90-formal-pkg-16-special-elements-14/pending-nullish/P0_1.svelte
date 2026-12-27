<script>
	import { called, fail, say } from './lib.js';
	const v100 = null;
	const v101 = undefined;
</script>

<svelte:boundary pending={null}><b>content</b>{say('evaluated', () => '!')}</svelte:boundary><svelte:boundary pending={undefined}><b>content</b>{say('evaluated', () => '!')}</svelte:boundary><svelte:boundary pending={v100}><b>content</b>{say('evaluated', () => '!')}</svelte:boundary><svelte:boundary pending={v101}><b>content</b>{say('evaluated', () => '!')}</svelte:boundary><svelte:boundary>gone{fail('a')}{#snippet failed(v280, v281)}<i>failed {v280} {called(v281)}</i>{/snippet}</svelte:boundary><svelte:boundary pending={v101}>gone{fail('b')}{#snippet failed(v102, v103)}<i>failed {v102} {called(v103)}</i>{/snippet}</svelte:boundary>
