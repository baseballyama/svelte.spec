<script>
	import { called, fail, say } from './lib.js';
	let { v787 } = $props();
	const v788 = say('l134');
</script>

{#if ''}{say('l135')}{'s136'}{:else}t137{fail('e85')}{'s138'}{/if}{fail('e86')}<svelte:boundary>{say('l143')}{'s144'}{fail('e87')}{#snippet failed(v789, v790)}{called(v790)}{'s139'}{/snippet}</svelte:boundary>
