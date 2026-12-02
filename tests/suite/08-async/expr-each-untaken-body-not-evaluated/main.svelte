{#each await Promise.resolve([]) as item}
	{await Promise.reject(new Error('body'))}
{:else}
	{await Promise.resolve(4)}
{/each}
{#each { length: 1 }}
	{@const data = await Promise.resolve('each')}
	{data}
{:else}
	{await Promise.reject(new Error('else'))}
{/each}
