{#if a}{/if}
{ #if  a }b{ /if }
{#if a}b{:else}c{/if}
{#if a}b{:else if c}d{/if}
{#if a}b{:else if c}{:else if d}e{:else}f{/if}
{
#if
(a)
}b{
:else
	if
c
}d{ :else }e{
/if
}
{#if /* { */ a}{#if b}c{:else}d{/if}{:else}e{/if}