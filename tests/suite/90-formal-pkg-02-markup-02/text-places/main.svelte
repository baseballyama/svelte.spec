{#if true}
	<p>&amp;&lt1</p>
{/if}
{#if false}{:else if false}{:else}
	<p>&#65&foo;</p>
{/if}
{#each [1] as _}
	<p>&#x42;&gt</p>
{/each}
{#each [] as _}{:else}
	<p>&#128;&copyx</p>
{/each}
{#key 1}
	<p>&nbsp;&</p>
{/key}
{#snippet s()}
	<p>&eacute;&#xg;</p>
{/snippet}
{@render s()}
<svelte:element this={'p'}>&ouml;&notit;</svelte:element>
<p>&lt;<b>&gt;</b>&amp;amp;</p>
