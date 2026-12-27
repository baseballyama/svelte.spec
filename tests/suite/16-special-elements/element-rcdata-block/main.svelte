<svelte:element this={'title'}>{#if true}a{/if}</svelte:element>
<svelte:element this={'textarea'}>{#each ['b', 'c'] as x}{x}{/each}</svelte:element>
