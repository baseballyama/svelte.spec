{#each a}{/each}
{#each a as b}{b}{/each}
{#each a, i}{i}{/each}
{#each a, b as c}{c}{/each}
{#each a as b, i}{b}{i}{/each}
{#each a as b (b)}{b}{/each}
{#each a as b, i (b)}{b}{i}{/each}
{#each a as b,i(b)}{b}{i}{/each}
{#each a as { c, d = 1, ...e } , i ( c ) }{c}{:else}f{/each}
{#each
a
as
[b, c]
}{b}{ :else }d{ /each }