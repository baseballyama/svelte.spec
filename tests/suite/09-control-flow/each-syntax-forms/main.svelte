{#each a as b}{b}{/each}
{#each a as b, i}{b}{i}{/each}
{#each a as b (b)}{b}{/each}
{#each a as b, i (b)}{b}{i}{/each}
{#each a as b(b)}{b}{/each}
{#each a as b,i(i)}{b}{/each}
{#each a as { x, y = 1 }, i (x)}{x}{y}{i}{/each}
{#each a as [x, ...rest]}{x}{rest}{/each}
{#each a as b}{b}{:else}empty{/each}
{#each a}x{/each}
{#each a, i}{i}{/each}
{#each a, i}{i}{:else}empty{/each}
{#each
	a
	as
	b ,
	i
	(b)
}{b}{i}{/each }
{#each as as as}{as}{/each}
{#each x.filter((y) => y) as b}{b}{ :else }e{ /each}
