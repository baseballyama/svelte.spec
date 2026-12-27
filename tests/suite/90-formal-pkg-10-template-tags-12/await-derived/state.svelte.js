export const state = $state({ s0: "1", s1: "x", s2: "0", instances: [] });

/** @type {Map<string, PromiseWithResolvers<string>>} */
const requests = new Map();
export const request = (q) => {
	if (!requests.has(q)) requests.set(q, Promise.withResolvers());
	return requests.get(q);
};
export const load = (q) => {
	console.log(`load ${q}`);
	return request(q).promise;
};
