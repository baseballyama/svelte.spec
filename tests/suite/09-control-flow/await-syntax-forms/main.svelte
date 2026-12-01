{#await p}a{/await}
{#await p}a{:then}b{/await}
{#await p}a{:then v}{v}{/await}
{#await p}a{:then v}{v}{:catch e}{e}{/await}
{#await p}a{:catch e}{e}{:then v}{v}{/await}
{#await p}a{:catch}b{/await}
{#await p then}b{/await}
{#await p then }b{/await}
{#await p then v}{v}{/await}
{#await p then v}{v}{:catch e}{e}{/await}
{#await p catch}b{/await}
{#await p catch e}{e}{/await}
{#await p catch e}{e}{:then v}{v}{/await}
{#await p then { a, b: [c] }}{a}{c}{/await}
{#await p}a{:then v }{v}{/await}
{#await then}a{/await}
{#await then then}a{/await}
{#await p}a{ :then}b{ :catch}c{ /await}
