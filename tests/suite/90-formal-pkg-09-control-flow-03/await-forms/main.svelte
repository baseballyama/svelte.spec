{#await a}{/await}
{#await a}b{:then}c{/await}
{#await a}b{:then c}{c}{/await}
{#await a}b{:catch}c{/await}
{#await a}b{:then c}{c}{:catch d}{d}{/await}
{#await a}b{:catch d}{d}{:then c}{c}{/await}
{#await a then}b{/await}
{#await a then }b{:catch d}{d}{/await}
{#await a then b}{b}{:catch}c{/await}
{#await a catch}b{:then}c{/await}
{#await a catch { message } }{message}{:then c}{c}{/await}
{ #await
a
then
[b]
}{b}{ :catch
c
}{c}{ /await }