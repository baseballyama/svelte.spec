<svelte:window onclickcapture={() => console.log('window capture')} onclick={() => console.log('window bubble')} />
<button onclick={() => console.log('button')}>b</button>
