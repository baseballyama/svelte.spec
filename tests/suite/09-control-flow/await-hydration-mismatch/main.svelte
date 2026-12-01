<output>{#await $effect.tracking() ? new Promise(() => {}) : 'server'}<i>pending</i>{:then value}<b>{value}</b>{/await}</output>
