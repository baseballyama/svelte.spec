<output>{#await $effect.tracking() ? 'client' : new Promise(() => {})}<i>pending</i>{:then v}<b>{v}</b>{/await}</output>
