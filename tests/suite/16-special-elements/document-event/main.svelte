<svelte:document onvisibilitychange={(e) => console.log('doc ' + e.type)} onclick={() => console.log('doc click')} />
<button onclick={() => console.log('button')}>b</button>
