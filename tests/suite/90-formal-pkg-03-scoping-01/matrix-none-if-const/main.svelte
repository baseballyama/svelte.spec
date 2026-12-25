{#if true}
	{@const b = 'inner'}
	<i>{typeof b}</i>
	{#if true}<i>{typeof b}</i>{/if}
{:else}
	<i>{typeof b}</i>
{/if}
{#if false}{@const b = 'other'}{typeof b}{:else}<i>{typeof b}</i>{/if}
<i>{typeof b}</i>
